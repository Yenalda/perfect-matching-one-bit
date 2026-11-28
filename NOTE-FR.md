# Un bit ne suffit pas pour résumer un bloc d’arêtes

**Yenalda, avec l’assistance de Codex (OpenAI)** · 28 novembre 2026

Imagine $n$ personnes à gauche et $n$ postes à droite. Une arête relie une personne à un poste qu’elle peut occuper. On cherche à attribuer un poste différent à chaque personne. Alice connaît l’état de certaines arêtes et Bob connaît l’état de toutes les autres. Si $n\ge3$, qu’Alice voit au moins deux arêtes et qu’il en reste au moins une pour Bob, **aucun message d’un seul bit ne permet à Bob de décider correctement dans tous les cas**.

L’idée est de regarder des graphes qui contiennent exactement les $n$ arêtes d’une attribution complète. Pour chacune de ces attributions qui utilise des arêtes des deux côtés du partage, Alice doit envoyer le bit opposé à celui qu’elle enverrait si elle ne voyait aucune arête active. Toutes ces attributions produisent donc le même bit. Bob devrait encore accepter si on échange les arêtes vues par Alice entre deux de ces attributions. Mais on peut choisir les deux attributions de façon que l’échange crée deux arêtes qui disputent la même personne ou le même poste. Le détail de ce choix se trouve dans la preuve générale. [Preuve](README.md)

Dans un circuit booléen, le théorème interdit de faire passer toutes les informations d’un bloc propre d’au moins deux entrées par un seul fil avant le calcul final. La preuve Lean traite tous les $n\ge3$ et vient avec un exemple à $n=2$ qui explique pourquoi cette limite est nécessaire.

Le programme local a aussi examiné les **65 518** blocs admissibles d’un graphe $4\times4$. Si Alice connaît exactement huit arêtes sur seize, ses observations peuvent laisser **entre 37 et 178 questions différentes** à résoudre sur les huit arêtes de Bob, selon le bloc. Pour indiquer précisément à Bob laquelle il doit résoudre, un message de longueur fixe demande **entre 6 et 8 bits**. [Table complète](cofactors-4.tsv)
