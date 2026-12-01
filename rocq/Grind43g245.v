(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75op. *)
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
               Grind43e506 Grind43g244.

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

Lemma CASCADE75op : forall w,
  hsteps (HB [658379; 150175; 78035; 30027; 15887; 3837; 2700; 559; 83; 33; 19; 0] 1244951 1 50054 ((1, 1) :: repeat (1, 2) 16948629 ++ (137595096, 2) :: (1, 1) :: repeat (1, 2) 329971548 ++ (705403273, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [658379; 150175; 78035; 30027; 15887; 3837; 2700; 559; 83; 33; 19; 0] 1244952 1 50055 (repeat (1, 2) 16948629 ++ (137595096, 2) :: (1, 1) :: repeat (1, 2) 329971548 ++ (705403273, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  (* step 11648: P POP *)
  rewrite NUM75X1458.
  apply (sPOP1 [658379; 150175; 78035; 30027; 15887; 3837; 2700; 559; 83; 33; 19; 0] 1244951 50054 (repeat (1, 2) 16948629 ++ (137595096, 2) :: (1, 1) :: repeat (1, 2) 329971548 ++ (705403273, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75oq: steps 11649-11649 of the CASCADE75 chain. *)
