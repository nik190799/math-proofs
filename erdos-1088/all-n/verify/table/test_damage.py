# Optional: python3 verify/table/test_damage.py DIR, where DIR is the folder of a complete run of run_all.sh, or of its group table.  Damages lists, limits and programs one at a time in a copy and checks that the part concerned does NOT close.
import sys,os,subprocess,tempfile,shutil,re
V=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); O=os.path.abspath(sys.argv[1]); os.environ.update(PYTHONDONTWRITEBYTECODE='1',LC_ALL='C'); bad=0
def case(title,part,edit,want='NOT CLOSED'):
    global bad; d=tempfile.mkdtemp()
    for f in os.listdir(O):
        if f!='v' and os.path.isfile(O+'/'+f): shutil.copy(O+'/'+f,d+'/'+f)
    shutil.copytree(V,d+'/v'); 
    if edit: edit(d)
    r=subprocess.run(['python3','v/table/part.py',part],cwd=d,capture_output=True,text=True); L=[l for l in r.stdout.splitlines() if l.strip()]; last=[l for l in L if 'CLOSED' in l][-1:] or [r.stderr[-200:]]
    ok=(r.returncode==0 and L[-1].startswith('CLOSED')) if want=='CLOSED' else (r.returncode!=0 and not (L and L[-1].startswith('CLOSED')))
    print('ok  ' if ok else 'BAD ',title,'->',part,'exit',r.returncode,'|',last[0][:170],flush=True); bad+=not ok; shutil.rmtree(d)
def sub(f,a,b,n=1):                      # replace in one file
    def e(d):
        p=d+'/'+f; s=open(p).read(); assert re.search(a,s,re.M),(f,a); os.remove(p); open(p,'w').write(re.sub(a,b,s,count=n,flags=re.M))
    return e
def both(*E):
    def e(d):
        for x in E: x(d)
    return e
def resum(name):                         # damage that also falsifies the stored sum: the mathematical test must notice it
    def e(d):
        import hashlib
        b=open(d+'/'+name,'rb').read(); p=d+'/v/table/lists.txt'; L=[('%s %d %s'%(name,b.count(b'\n'),hashlib.sha256(b).hexdigest()) if l.split()[0]==name else l) for l in open(p).read().splitlines()]; open(p,'w').write('\n'.join(L)+'\n')
    return e
case('undamaged','places22',None,'CLOSED'); case('undamaged','lists13',None,'CLOSED')
case('one set of P12.txt removed','places12',sub('P12.txt',r'^P.*\n','')); case('one number of P11.txt changed','listK7',sub('P11.txt',r'(\d)$','1\\1'))
case('one set removed from the output of cls13a','lists13',sub('cls13a_0.out',r'^P.*\n','')); case('... and its count lowered','lists13',both(sub('cls13a_0.out',r'^P 0 1 2 3 4 5 6 7 8 9 10 11 12\n',''),lambda d:sub('cls13a_0.out',r'sets (\d+)$',lambda m:'sets %d'%(int(m[1])-1))(d)))
case('a piece of the classification left out','lists12',sub('v/table/part.py',r'97,99,335','97,99,334'))
case('all families removed from cls11a_0','lists11',sub('cls11a_0.out',r'^FAMILY.*\n','',0))
case('the widest 13-point set outside the families removed, sum adjusted','ex13',both(sub('P13.txt',r'^P 0 6 10 12 14 16 17 18 20 22 24 28 34\n',''),resum('P13.txt')))
case('one family removed from fam13.txt, sum adjusted','ex13',both(sub('fam13.txt',r'^1.*\n',''),resum('fam13.txt')))
case('one open window removed','arcs_second',sub('arcs3.out',r'^OPEN.*\n','')); case('one half circle removed','arcs_second',sub('arcs4.out',r'^circle.*open 0.*\n',''))
case('limit 629 -> 560 in the second pass','arcs_second',sub('v/table/part.py',r"\['\./arcs','629','14','1'\],apin\(\)\+","['./arcs','560','14','1'],apin()+"))
case('limit 210 -> 20 for the 13-point families','fam13_0',sub('v/table/part.py','lim=210','lim=20'))
case('a critical set removed, sum adjusted','places11',both(sub('v/table/critical.txt',r'^P.*\n',''),resum('v/table/critical.txt')))
case('6: 667 -> 666','table',sub('v/table/table.py',r'6:\(667','6:(666')); case('7: line cap 21 -> 22','table',sub('v/table/table.py',r'2378,21','2378,22')); case('8: 7672 -> 7600','table',sub('v/table/table.py','7672','7600'))
case('one of the 1520 sets removed','places22',sub('Q22.txt',r'^P.*\n','')); case('one of the 1520 sets removed, sum adjusted','ex22',both(sub('Q22.txt',r'^P.*\n',''),resum('Q22.txt')))
case('a set lost in one of the two programs','lists22',sub('s7_3.out',r'^P.*\n',''))
case('{0,...,24} removed from K8.txt','n8_5',sub('K8.txt',r'^P 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24\n',''))
case('44 -> 34 points for n = 8 ({0,...,33} is 8-free)','n8_%d'%((1711-1)%6),sub('v/table/part.py',r"'8','44','22','25'","'8','34','25','25'"))
case('wrong sum for line6.txt','line6',sub('v/table/lists.txt',r'^line6.txt 1317 1','line6.txt 1317 2'))
# the whole script
def whole(title,edit,part):
    global bad; d=tempfile.mkdtemp(); shutil.copytree(V,d+'/verify'); edit(d)
    r=subprocess.run(['sh',d+'/verify/run_all.sh',d+'/out','table'],capture_output=True,text=True); ok=r.returncode==1 and 'FAILED: '+part in r.stdout and 'closed: the' not in r.stdout; print('ok  ' if ok else 'BAD ','run_all.sh:',title,'-> exit',r.returncode,'|',r.stdout.strip().splitlines()[-1][:150],flush=True); bad+=not ok; shutil.rmtree(d)
whole('a program that does not compile',sub('verify/table/places_n.cpp','int main','int maim'),'compile_places_n')
print('ALL DAMAGES NOTICED' if not bad else '%d DAMAGES NOT NOTICED'%bad); sys.exit(bad>0)
