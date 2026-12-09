import cypari2; pari=cypari2.Pari(); pari.allocatemem(2*10**9)
for name,eq in [('half A (a only): W^2 = 3Y^4-30Y^2+43','y^2-(3*x^4-30*x^2+43)'),
                ('half B (b only): W^2 = 3X^4-30X^2+171','y^2-(3*x^4-30*x^2+171)')]:
    E=pari.ellinit(pari.ellfromeqn(pari(eq)))
    E=pari.ellminimalmodel(E)
    print(name); print('  minimal model',E[:5],' conductor',pari.ellglobalred(E)[0])
    print('  ellrank',pari.ellrank(E)[:3],' analytic rank',pari.ellanalyticrank(E)[0],' torsion',pari.elltors(E)[0])
