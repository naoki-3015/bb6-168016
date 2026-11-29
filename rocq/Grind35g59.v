(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67cm. *)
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
               Grind35g58.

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

Lemma CASCADE67cm : forall w,
  hsteps (HB [6015; 3793; 513; 328; 41; 14; 5] 33023 1 56165 (repeat (1, 2) 186700 ++ (850383, 2) :: (1, 1) :: repeat (1, 2) 1895810 ++ (1701791, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [6015; 3793; 513; 328; 41; 14; 5] 219723 1 429565 ((850383, 2) :: (1, 1) :: repeat (1, 2) 1895810 ++ (1701791, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 219723 with (33023 + 186700)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 429565 with (56165 + 2 * 186700)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2520: M pop12 (186700,) *)
  apply (pop12 186700 [6015; 3793; 513; 328; 41; 14; 5] 33023 56165 ((850383, 2) :: (1, 1) :: repeat (1, 2) 1895810 ++ (1701791, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67cn: steps 2521-2526 of the CASCADE67 chain. *)
