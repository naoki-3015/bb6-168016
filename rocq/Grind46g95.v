(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ev. *)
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
               Grind46s Grind46g94.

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

Lemma CASCADE78ev : forall w,
  hsteps (HB [2668685; 1634820; 292043; 184215; 22559; 13265; 2599; 1592; 229; 44; 20] 444391 1 3 (repeat (1, 2) 23884069 ++ (110958364, 2) :: (1, 1) :: repeat (1, 2) 271052975 ++ (1287173527, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [2668685; 1634820; 292043; 184215; 22559; 13265; 2599; 1592; 229; 44; 20] 24328460 1 47768141 ((110958364, 2) :: (1, 1) :: repeat (1, 2) 271052975 ++ (1287173527, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78rev1.
  rewrite S78rev2.
  (* step 4170: M pop12 (23884069,) *)
  apply (pop12 23884069 [2668685; 1634820; 292043; 184215; 22559; 13265; 2599; 1592; 229; 44; 20] 444391 3 ((110958364, 2) :: (1, 1) :: repeat (1, 2) 271052975 ++ (1287173527, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78rev3.
Qed.

(* CASCADE78ew: steps 4171-4226 of the CASCADE78 chain. *)
