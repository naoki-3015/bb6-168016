(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78akd. *)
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
               Grind46g617.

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

Lemma CASCADE78akd : forall w,
  hsteps (HB [12144; 1339; 263; 158; 20; 0] 21100 1 18709 (repeat (1, 2) 94061 ++ (146787, 2) :: (1, 1) :: repeat (1, 2) 500992 ++ (8066139, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [12144; 1339; 263; 158; 20; 0] 115161 1 206831 ((146787, 2) :: (1, 1) :: repeat (1, 2) 500992 ++ (8066139, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 115161 with (21100 + 94061)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 206831 with (18709 + 2 * 94061)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 25861: M pop12 (94061,) *)
  apply (pop12 94061 [12144; 1339; 263; 158; 20; 0] 21100 18709 ((146787, 2) :: (1, 1) :: repeat (1, 2) 500992 ++ (8066139, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78ake: steps 25862-25867 of the CASCADE78 chain. *)
