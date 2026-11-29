(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67dy. *)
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
               Grind35e23 Grind35e6 Grind35g80.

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

Lemma CASCADE67dy : forall w,
  hsteps (HB [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541647 1 2181330 ((1, 1) :: repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541648 1 2181331 (repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 3714: P POP *)
  rewrite NUM67X479.
  rewrite NUM67X480.
  apply (sPOP1 [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 9541647 2181330 (repeat (1, 2) 25165240 ++ (15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67dz: steps 3715-3715 of the CASCADE67 chain. *)
