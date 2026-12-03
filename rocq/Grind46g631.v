(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78akx. *)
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
               Grind46g630.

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

Lemma CASCADE78akx : forall w,
  hsteps (HB [83000; 13611; 7013; 264; 35; 20; 0] 119030 1 136517 (repeat (1, 2) 460655 ++ (244307, 2) :: (1, 1) :: repeat (1, 2) 2297552 ++ (1173483, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [83000; 13611; 7013; 264; 35; 20; 0] 579685 1 1057827 ((244307, 2) :: (1, 1) :: repeat (1, 2) 2297552 ++ (1173483, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 579685 with (119030 + 460655)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1057827 with (136517 + 2 * 460655)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 26431: M pop12 (460655,) *)
  apply (pop12 460655 [83000; 13611; 7013; 264; 35; 20; 0] 119030 136517 ((244307, 2) :: (1, 1) :: repeat (1, 2) 2297552 ++ (1173483, 2) :: (1, 1) :: repeat (1, 2) 19229856 ++ (48945612, 2) :: (1, 1) :: repeat (1, 2) 213124188 ++ (291481889, 2) :: (1, 1) :: repeat (1, 2) 1856526372 ++ (857105826, 2) :: (1, 1) :: repeat (1, 2) 10298636490 ++ (11669896081, 2) :: (1, 1) :: repeat (1, 2) 94632153030 ++ (48377066484, 2) :: (1, 1) :: repeat (1, 2) 517453499164 ++ (417830148212, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78aky: steps 26432-26437 of the CASCADE78 chain. *)
