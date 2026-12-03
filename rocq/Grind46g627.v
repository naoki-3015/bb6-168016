(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78aks. *)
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
               Grind46g626.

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

Lemma CASCADE78aks : forall w,
  hsteps (HB [59513; 36672; 6591; 1053; 102; 0] 25217 1 3 (repeat (1, 2) 230326 ++ (16846, 2) :: (1, 1) :: repeat (1, 2) 1148774 ++ (5768589, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [59513; 36672; 6591; 1053; 102; 0] 255543 1 460655 ((16846, 2) :: (1, 1) :: repeat (1, 2) 1148774 ++ (5768589, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 255543 with (25217 + 230326)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 460655 with (3 + 2 * 230326)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 26328: M pop12 (230326,) *)
  apply (pop12 230326 [59513; 36672; 6591; 1053; 102; 0] 25217 3 ((16846, 2) :: (1, 1) :: repeat (1, 2) 1148774 ++ (5768589, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78akt: steps 26329-26335 of the CASCADE78 chain. *)
