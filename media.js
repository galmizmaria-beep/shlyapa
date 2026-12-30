function dataURL(file){return new Promise((resolve,reject)=>{let r=new FileReader();r.onload=()=>resolve(r.result);r.onerror=()=>reject(r.error);r.readAsDataURL(file)})}
const IMAGE_OPT_LIMIT=80*1024*1024;
function bytesEqual(a,b){if(a.length!==b.length)return false;for(let i=0;i<a.length;i++)if(a[i]!==b[i])return false;return true;}
function joinImageBytes(parts){let n=parts.reduce((s,p)=>s+p.length,0),out=new Uint8Array(n),off=0;for(let p of parts){out.set(p,off);off+=p.length;}return out;}
function imageU32be(a,p){return new DataView(a.buffer,a.byteOffset,a.byteLength).getUint32(p,false);}
function imageU32le(a,p){return new DataView(a.buffer,a.byteOffset,a.byteLength).getUint32(p,true);}
function imageU24le(a,p){return a[p]|(a[p+1]<<8)|(a[p+2]<<16);}
function imageU16le(a,p){return a[p]|(a[p+1]<<8);}
function imageTag(a,p){return String.fromCharCode(a[p],a[p+1],a[p+2],a[p+3]);}
const imageCrcTable=Uint32Array.from({length:256},(_,c)=>{for(let j=0;j<8;j++)c=c&1?0xedb88320^(c>>>1):c>>>1;return c>>>0;});
function imageCrc32(a){let crc=0xffffffff;for(let v of a)crc=imageCrcTable[(crc^v)&255]^(crc>>>8);return (crc^0xffffffff)>>>0;}
async function imageDeflate(bytes,decompress=false){
 let C=decompress?globalThis.DecompressionStream:globalThis.CompressionStream;if(!C)throw Error('Missing stream compression');
 let reader=new Blob([bytes]).stream().pipeThrough(new C('deflate')).getReader(),chunks=[],size=0;
 try{for(;;){let x=await reader.read();if(x.done)break;if((size+=x.value.length)>IMAGE_OPT_LIMIT){await reader.cancel();throw Error('Image decompression limit');}chunks.push(x.value);}}finally{reader.releaseLock();}
 return joinImageBytes(chunks);
}
function makePngIdat(data){let a=new Uint8Array(data.length+12),d=new DataView(a.buffer);d.setUint32(0,data.length,false);a.set([73,68,65,84],4);a.set(data,8);d.setUint32(data.length+8,imageCrc32(a.subarray(4,data.length+8)),false);return a;}
function imagePaeth(a,b,c){let p=a+b-c,pa=Math.abs(p-a),pb=Math.abs(p-b),pc=Math.abs(p-c);return pa<=pb&&pa<=pc?a:pb<=pc?b:c;}
function pngUnfilter(filtered,rowBytes,bpp,height){
 if(filtered.length!==(rowBytes+1)*height)throw Error('Unexpected PNG scanline size');
 let raw=new Uint8Array(rowBytes*height);
 for(let y=0;y<height;y++){let source=y*(rowBytes+1),target=y*rowBytes,t=filtered[source];if(t>4)throw Error('Unknown PNG filter');
  for(let x=0;x<rowBytes;x++){let left=x>=bpp?raw[target+x-bpp]:0,above=y?raw[target+x-rowBytes]:0,corner=y&&x>=bpp?raw[target+x-rowBytes-bpp]:0,p=t===0?0:t===1?left:t===2?above:t===3?(left+above)>>1:imagePaeth(left,above,corner);raw[target+x]=(filtered[source+x+1]+p)&255;}
 }
 return raw;
}
function pngRefilter(raw,rowBytes,bpp,height){
 let filtered=new Uint8Array((rowBytes+1)*height),row=new Uint8Array(rowBytes),selected=new Uint8Array(rowBytes);
 for(let y=0;y<height;y++){let off=y*rowBytes,target=y*(rowBytes+1),best=Infinity,bestType=0;
  for(let t=0;t<5;t++){let score=0;for(let x=0;x<rowBytes;x++){let a=x>=bpp?raw[off+x-bpp]:0,b=y?raw[off+x-rowBytes]:0,c=y&&x>=bpp?raw[off+x-rowBytes-bpp]:0,p=t===0?0:t===1?a:t===2?b:t===3?(a+b)>>1:imagePaeth(a,b,c),v=(raw[off+x]-p)&255;row[x]=v;score+=v<128?v:256-v;}if(score<best){best=score;bestType=t;selected.set(row);}}
  filtered[target]=bestType;filtered.set(selected,target+1);
 }
 return filtered;
}
async function optimizePngLossless(a){
 if(a.length<45||!bytesEqual(a.subarray(0,8),new Uint8Array([137,80,78,71,13,10,26,10])))return a;
 let chunks=[],idat=[],pos=8,start=-1,stop=-1,ended=false,ihdr=null,hasEnd=false;while(pos<a.length){if(pos+12>a.length)return a;let n=imageU32be(a,pos),end=pos+12+n;if(end>a.length)return a;let tag=imageTag(a,pos+4);if(!chunks.length){if(tag!=='IHDR'||n!==13)return a;ihdr=a.subarray(pos+8,pos+21);}
  if(tag==='IDAT'){if(ended)return a;if(imageCrc32(a.subarray(pos+4,end-4))!==imageU32be(a,end-4))return a;if(start<0)start=chunks.length;stop=chunks.length;idat.push(a.subarray(pos+8,end-4));}else if(start>=0)ended=true;
  chunks.push(a.subarray(pos,end));pos=end;if(tag==='IEND'){hasEnd=true;break;}
 }
 if(!hasEnd||pos!==a.length||start<0||!ihdr)return a;
 let original=joinImageBytes(idat),best=original; // merging IDAT chunks alone is safe
 if(globalThis.DecompressionStream&&globalThis.CompressionStream){
  try{let filtered=await imageDeflate(original,true),repacked=await imageDeflate(filtered);if(repacked.length<best.length&&bytesEqual(filtered,await imageDeflate(repacked,true)))best=repacked;
   // Refiter only standard non-interlaced data and reasonably sized images. Preserve raw
   // scanline bytes, including transparent hidden RGB and sub-byte sample padding.
   let width=imageU32be(ihdr,0),height=imageU32be(ihdr,4),bits=ihdr[8],channels={0:1,2:3,3:1,4:2,6:4}[ihdr[9]],bpp=Math.max(1,Math.ceil(bits*channels/8)),rowBytes=Math.ceil(width*bits*channels/8);
   if(width&&height&&channels&&ihdr[10]===0&&ihdr[11]===0&&ihdr[12]===0&&[1,2,4,8,16].includes(bits)&&rowBytes*height<=16*1024*1024&&filtered.length===(rowBytes+1)*height){
    let raw=pngUnfilter(filtered,rowBytes,bpp,height),alternate=pngRefilter(raw,rowBytes,bpp,height),candidate=await imageDeflate(alternate);
    if(candidate.length<best.length&&bytesEqual(raw,pngUnfilter(await imageDeflate(candidate,true),rowBytes,bpp,height)))best=candidate;
   }
  }catch{} // no stream support/large image: original coded bytes remain valid
 }
 let result=joinImageBytes([a.subarray(0,8),...chunks.slice(0,start),makePngIdat(best),...chunks.slice(stop+1)]);
 return result.length<a.length?result:a;
}
// GIF: keep the original logical screen, frame descriptors, color tables, GCEs,
// application/comment/plain-text extensions, frame order, delays and disposal. Each
// frame's LZW stream is repacked, optionally recompressed, then decoded and compared.
function gifReadSubblocks(a,pos){let parts=[],start=pos;for(;;){if(pos>=a.length)throw Error('Truncated GIF');let n=a[pos++];if(!n)break;if(pos+n>a.length)throw Error('Truncated GIF sub-block');parts.push(a.subarray(pos,pos+n));pos+=n;}return {data:joinImageBytes(parts),start,end:pos};}
function gifPackSubblocks(data){let a=new Uint8Array(data.length+Math.ceil(data.length/255)+1),p=0;for(let i=0;i<data.length;i+=255){let n=Math.min(255,data.length-i);a[p++]=n;a.set(data.subarray(i,i+n),p);p+=n;}a[p]=0;return a;}
function gifDecodeLzw(data,min,count){
 if(min<2||min>8||count<=0||count>16*1024*1024)throw Error('Unsupported GIF size');
 let clear=1<<min,end=clear+1,next=end+1,width=min+1,pos=0,buf=0,nb=0,old=-1,first=0,k=0,output=new Uint8Array(count),prefix=new Int16Array(4096),suffix=new Uint8Array(4096),stack=new Uint8Array(4097);
 function code(){while(nb<width){if(pos>=data.length)return -1;buf|=data[pos++]<<nb;nb+=8;}let c=buf&((1<<width)-1);buf>>>=width;nb-=width;return c;}
 for(;;){let c=code();if(c<0)throw Error('No GIF end code');if(c===clear){next=end+1;width=min+1;old=-1;continue;}if(c===end){if(k!==count)throw Error('GIF index count mismatch');return output;}
  if(old<0){if(c>=clear||k>=count)throw Error('Invalid GIF first code');output[k++]=first=c;old=c;continue;}
  let original=c,n=0;if(c===next){stack[n++]=first;c=old;}else if(c>next||c===next)throw Error('Invalid GIF dictionary code');
  while(c>=clear){if(c<end+1||c>=next||n>=4096)throw Error('GIF dictionary loop');stack[n++]=suffix[c];c=prefix[c];}
  first=c;stack[n++]=c;if(k+n>count)throw Error('Too many GIF pixels');while(n)output[k++]=stack[--n];
  if(next<4096){prefix[next]=old;suffix[next]=first;next++;if(next===(1<<width)&&width<12)width++;}
  old=original;
 }
}
function gifEncodeLzw(pixels,min){
 let clear=1<<min,end=clear+1,next=end+1,width=min+1,dict=new Map(),output=new Uint8Array(Math.ceil(pixels.length*1.6)+64),pos=0,buf=0,bits=0;
 const emit=c=>{buf|=c<<bits;bits+=width;while(bits>=8){if(pos>=output.length)throw Error('GIF encode limit');output[pos++]=buf&255;buf>>>=8;bits-=8;}};
 emit(clear);let p=pixels[0];if(p>=clear)throw Error('Invalid GIF palette index');
 for(let i=1;i<pixels.length;i++){let c=pixels[i];if(c>=clear)throw Error('Invalid GIF palette index');let key=(p<<8)|c,found=dict.get(key);if(found!==undefined){p=found;continue;}emit(p);
  if(next<4096){dict.set(key,next++);if(next>(1<<width)&&width<12)width++;}
  else{emit(clear);dict.clear();next=end+1;width=min+1;}p=c;
 }
 emit(p);if(next===(1<<width)&&width<12)width++;emit(end);if(bits)output[pos++]=buf&255;return output.subarray(0,pos);
}
function optimizeGifLossless(a){
 if(a.length<14||!['GIF87a','GIF89a'].includes(String.fromCharCode(...a.subarray(0,6))))return a;
 let pos=13;if(a[10]&128)pos+=3*(1<<((a[10]&7)+1));if(pos>a.length)return a;
 let parts=[a.subarray(0,pos)],pixelsTotal=0,frames=0;
 while(pos<a.length){let start=pos,mark=a[pos++];if(mark===0x3b){if(!frames||pos!==a.length)return a;parts.push(a.subarray(start,pos));let result=joinImageBytes(parts);return result.length<a.length?result:a;}
  if(mark===0x21){if(pos>=a.length)return a;pos++;let b=gifReadSubblocks(a,pos);pos=b.end;parts.push(a.subarray(start,pos));continue;}
  if(mark!==0x2c||pos+9>a.length)return a;let width=imageU16le(a,pos+4),height=imageU16le(a,pos+6),packed=a[pos+8];pos+=9;if(packed&128)pos+=3*(1<<((packed&7)+1));if(pos>=a.length||!width||!height)return a;
  let min=a[pos++],b=gifReadSubblocks(a,pos),best=b.data,count=width*height;frames++;pixelsTotal+=count;
  // Don't decode enormous animations; repacking the existing blocks preserves everything.
  if(pixelsTotal<=32*1024*1024&&min>=2&&min<=8){try{let pixels=gifDecodeLzw(b.data,min,count),encoded=gifEncodeLzw(pixels,min);if(encoded.length<best.length&&bytesEqual(pixels,gifDecodeLzw(encoded,min,count)))best=encoded;}catch{}}
  let packedData=gifPackSubblocks(best),original=a.subarray(pos,b.end);parts.push(a.subarray(start,pos),packedData.length<original.length?packedData:original);pos=b.end;
 }
 return a;
}
// JPEG: only remove legal FF marker-fill bytes from the pre-SOS marker stream.
// Preserve all coefficients, Huffman/quantization tables, metadata and scan bytes.
function optimizeJpegLossless(a){
 if(a.length<4||a[0]!==255||a[1]!==216)return a;
 let parts=[a.subarray(0,2)],pos=2;while(pos<a.length){let start=pos;if(a[pos]!==255)return a;while(pos<a.length&&a[pos]===255)pos++;if(pos>=a.length)return a;let mark=a[pos++];if(mark===0x00||mark===0xd8)return a;
  if(mark===0xda||mark===0xd9){parts.push(a.subarray(pos-2));let result=joinImageBytes(parts);return result.length<a.length?result:a;}
  if(mark===1||mark>=0xd0&&mark<=0xd7){parts.push(a.subarray(pos-2,pos));continue;}
  if(pos+2>a.length)return a;let n=(a[pos]<<8)|a[pos+1];if(n<2||pos+n>a.length)return a;parts.push(a.subarray(pos-2,pos+n));pos+=n;
 }
 return a;
}
// WebP: simplify a featureless extended container to its identical VP8/VP8L
// payload only when headers agree. Animated or metadata-bearing files stay untouched.
function optimizeWebpLossless(a){
 if(a.length<30||imageTag(a,0)!=='RIFF'||imageTag(a,8)!=='WEBP'||imageU32le(a,4)+8!==a.length)return a;
 let pos=12,parts=[];while(pos<a.length){if(pos+8>a.length)return a;let n=imageU32le(a,pos+4),end=pos+8+n+(n&1);if(end>a.length)return a;parts.push({tag:imageTag(a,pos),data:a.subarray(pos+8,pos+8+n),chunk:a.subarray(pos,end)});pos=end;}
 if(parts.length!==2||parts[0].tag!=='VP8X'||parts[0].data.length!==10||parts[0].data[0]!==0||parts[0].data[1]||parts[0].data[2]||parts[0].data[3])return a;
 let w=imageU24le(parts[0].data,4)+1,h=imageU24le(parts[0].data,7)+1,p=parts[1].data,actualW=0,actualH=0;if(parts[1].tag==='VP8L'&&p.length>=5&&p[0]===0x2f){let n=imageU32le(p,1);actualW=(n&0x3fff)+1;actualH=((n>>>14)&0x3fff)+1;if((n>>>28)&1)return a; // alpha flag would conflict with VP8X
 }else if(parts[1].tag==='VP8 '&&p.length>=10&&!(p[0]&1)&&p[3]===0x9d&&p[4]===1&&p[5]===0x2a){actualW=imageU16le(p,6)&0x3fff;actualH=imageU16le(p,8)&0x3fff;}else return a;
 if(w!==actualW||h!==actualH)return a;
 let header=a.slice(0,12);new DataView(header.buffer).setUint32(4,4+parts[1].chunk.length,true);return joinImageBytes([header,parts[1].chunk]);
}
async function compressImage(src){
 if(typeof src!=='string')return src;let match=/^data:(image\/(?:png|jpe?g|webp|gif|avif));base64,/i.exec(src);if(!match)return src;
 try{let raw=atob(src.slice(match[0].length));if(raw.length>35*1024*1024)return src;let a=Uint8Array.from(raw,c=>c.charCodeAt(0)),mime=match[1].toLowerCase(),out=a;
  if(mime==='image/png')out=await optimizePngLossless(a);else if(mime==='image/gif')out=optimizeGifLossless(a);else if(mime==='image/jpeg'||mime==='image/jpg')out=optimizeJpegLossless(a);else if(mime==='image/webp')out=optimizeWebpLossless(a);
  if(out.length>=a.length)return src;let data=await dataURL(new Blob([out],{type:mime}));return data.length<src.length?data:src;
 }catch{return src;}
}
// Optimize all embedded images, including questions, chapter artwork and additional
// helpers. Deduplicate identical sources, leave the original project and audio untouched.
async function optimizeProjectImages(copy){let memo=new Map();async function visit(v){for(let k of Object.keys(v)){let x=v[k];if(typeof x==='string'&&/^data:image\//i.test(x)){if(!memo.has(x))memo.set(x,await compressImage(x));v[k]=memo.get(x);}else if(x&&typeof x==='object')await visit(x);}}await visit(copy);return copy;}

async function readMedia(file){if(!/^(image\/(png|jpe?g|webp|gif|avif)|audio\/[a-z0-9.+-]+)$/i.test(file.type))throw Error('Формат файла не поддерживается. Используйте PNG, JPG, WebP, GIF или аудио.');if(file.size>35*1024*1024)throw Error('Файл слишком большой (максимум 35 МБ). Сожмите его перед загрузкой.');let v=await dataURL(file);if(!file.type.startsWith('image/'))return v;let img=new Image();img.src=v;try{await img.decode();if(!img.naturalWidth||!img.naturalHeight)throw Error();}catch{throw Error('Изображение повреждено или не поддерживается браузером. Выберите другой файл.');}return compressImage(v);}

// Validate all embedded media in imported projects, without altering the source.
async function validateProjectMedia(project){
 const seen=new Set(),items=[];
 function visit(v,path){if(typeof v==='string'&&/^data:(image|audio)\//i.test(v)){if(!seen.has(v)){seen.add(v);items.push([v,path])}}else if(v&&typeof v==='object'){for(let k of Object.keys(v))visit(v[k],path+'.'+k)}}
 visit(project,'Проект');
 for(const [src,path] of items){
  if(/^data:image\//i.test(src)){
   try{if(!/^data:image\/(png|jpe?g|webp|gif|avif);base64,[A-Za-z0-9+/=]+$/i.test(src))throw Error();let img=new Image();img.src=src;await img.decode();if(!img.naturalWidth||!img.naturalHeight)throw Error()}catch{throw Error('Повреждённое или неподдерживаемое изображение: '+path)}
  }else{
   if(!/^data:audio\/[a-z0-9.+-]+;base64,[A-Za-z0-9+/=]+$/i.test(src))throw Error('Повреждённое аудио: '+path);
   await new Promise((resolve,reject)=>{let audio=new Audio(),timer;const finish=ok=>{clearTimeout(timer);audio.onloadedmetadata=null;audio.onerror=null;audio.removeAttribute('src');if(ok)resolve();else reject(Error('Повреждённое или неподдерживаемое аудио: '+path))};timer=setTimeout(()=>finish(false),7000);audio.onloadedmetadata=()=>finish(true);audio.onerror=()=>finish(false);audio.preload='metadata';audio.src=src})
  }
 }
 return project;
}
