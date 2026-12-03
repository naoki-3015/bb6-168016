(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78agi. *)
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
               Grind46e315 Grind46e342 Grind46g559.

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

Lemma CASCADE78agi : forall w,
  hsteps (HB [80965; 7468; 2295; 1457; 165; 110; 19; 0] 160185 1 225470 ((1, 1) :: repeat (1, 2) 585336 ++ (2310625, 2) :: (1, 1) :: repeat (1, 2) 9048324 ++ (87588092, 2) :: (1, 1) :: repeat (1, 2) 928263184 ++ (4570158572, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [80965; 7468; 2295; 1457; 165; 110; 19; 0] 160186 1 225471 (repeat (1, 2) 585336 ++ (2310625, 2) :: (1, 1) :: repeat (1, 2) 9048324 ++ (87588092, 2) :: (1, 1) :: repeat (1, 2) 928263184 ++ (4570158572, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  (* step 23042: P POP *)
  rewrite NUM78X3253.
  rewrite NUM78X3254.
  apply (sPOP1 [80965; 7468; 2295; 1457; 165; 110; 19; 0] 160185 225470 (repeat (1, 2) 585336 ++ (2310625, 2) :: (1, 1) :: repeat (1, 2) 9048324 ++ (87588092, 2) :: (1, 1) :: repeat (1, 2) 928263184 ++ (4570158572, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78agj: steps 23043-23043 of the CASCADE78 chain. *)
