(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ahd. *)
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
               Grind46g569.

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

Lemma CASCADE78ahd : forall w,
  hsteps (HB [13497; 5503; 3744; 568; 58; 5] 25160 1 15801 (repeat (1, 2) 83512 ++ (491690, 2) :: (1, 1) :: repeat (1, 2) 1522604 ++ (5908212, 2) :: (1, 1) :: repeat (1, 2) 20407276 ++ (46773538, 2) :: (1, 1) :: repeat (1, 2) 928263184 ++ (4570158572, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [13497; 5503; 3744; 568; 58; 5] 108672 1 182825 ((491690, 2) :: (1, 1) :: repeat (1, 2) 1522604 ++ (5908212, 2) :: (1, 1) :: repeat (1, 2) 20407276 ++ (46773538, 2) :: (1, 1) :: repeat (1, 2) 928263184 ++ (4570158572, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 108672 with (25160 + 83512)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 182825 with (15801 + 2 * 83512)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 23794: M pop12 (83512,) *)
  apply (pop12 83512 [13497; 5503; 3744; 568; 58; 5] 25160 15801 ((491690, 2) :: (1, 1) :: repeat (1, 2) 1522604 ++ (5908212, 2) :: (1, 1) :: repeat (1, 2) 20407276 ++ (46773538, 2) :: (1, 1) :: repeat (1, 2) 928263184 ++ (4570158572, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78ahe: steps 23795-23850 of the CASCADE78 chain. *)
