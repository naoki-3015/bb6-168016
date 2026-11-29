(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67ci. *)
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
               Grind35g54.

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

Lemma CASCADE67ci : forall w,
  hsteps (HB [186700; 56163; 33023; 6015; 3793; 513; 328; 41; 14; 5] 341028 1 130296 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 882755 ++ (5493413, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [186700; 56163; 33023; 6015; 3793; 513; 328; 41; 14; 5] 341029 1 130298 ((1, 1) :: repeat (1, 2) 882755 ++ (5493413, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 341029 with (341028 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 130298 with (130296 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2503: M pop12 (1,) *)
  apply (pop12 1 [186700; 56163; 33023; 6015; 3793; 513; 328; 41; 14; 5] 341028 130296 ((1, 1) :: repeat (1, 2) 882755 ++ (5493413, 2) :: (1, 1) :: repeat (1, 2) 11731723 ++ (65911597, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67cj: steps 2504-2504 of the CASCADE67 chain. *)
