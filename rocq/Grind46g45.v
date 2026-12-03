(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78bu. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind46g44.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE78bu : forall w,
  hsteps (HB [46023; 24493; 2432; 923; 597; 93; 50; 14; 5] 29577 1 3 (repeat (1, 2) 120753 ++ (578639, 2) :: (1, 1) :: repeat (1, 2) 4458608 ++ (26688152, 2) :: (1, 1) :: repeat (1, 2) 59688368 ++ (558158994, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [46023; 24493; 2432; 923; 597; 93; 50; 14; 5] 150330 1 241509 ((578639, 2) :: (1, 1) :: repeat (1, 2) 4458608 ++ (26688152, 2) :: (1, 1) :: repeat (1, 2) 59688368 ++ (558158994, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 150330 with (29577 + 120753)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 241509 with (3 + 2 * 120753)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1979: M pop12 (120753,) *)
  apply (pop12 120753 [46023; 24493; 2432; 923; 597; 93; 50; 14; 5] 29577 3 ((578639, 2) :: (1, 1) :: repeat (1, 2) 4458608 ++ (26688152, 2) :: (1, 1) :: repeat (1, 2) 59688368 ++ (558158994, 2) :: (1, 1) :: repeat (1, 2) 1509873968 ++ (55113604791, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78bv: steps 1980-2035 of the CASCADE78 chain. *)
