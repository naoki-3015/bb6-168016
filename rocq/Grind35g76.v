(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67dt. *)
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
               Grind35g75.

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

Lemma CASCADE67dt : forall w,
  hsteps (HB [65401; 9011; 1391; 225; 48; 5] 115216 1 96627 (repeat (1, 2) 334928 ++ (1143218, 2) :: (1, 1) :: repeat (1, 2) 4770822 ++ (2181329, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [65401; 9011; 1391; 225; 48; 5] 450144 1 766483 ((1143218, 2) :: (1, 1) :: repeat (1, 2) 4770822 ++ (2181329, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 450144 with (115216 + 334928)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 766483 with (96627 + 2 * 334928)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3698: M pop12 (334928,) *)
  apply (pop12 334928 [65401; 9011; 1391; 225; 48; 5] 115216 96627 ((1143218, 2) :: (1, 1) :: repeat (1, 2) 4770822 ++ (2181329, 2) :: (1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67du: steps 3699-3705 of the CASCADE67 chain. *)
