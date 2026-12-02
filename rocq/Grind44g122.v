(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76gt. *)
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
               Grind44s Grind44g121.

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

Lemma CASCADE76gt : forall w,
  hsteps (HB [4072330; 1399851; 843614; 101602; 12484; 5455; 3518; 428; 57; 5] 7532232 1 4753228 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 22424980 ++ (42614562, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [4072330; 1399851; 843614; 101602; 12484; 5455; 3518; 428; 57; 5] 7532233 1 4753230 ((1, 1) :: repeat (1, 2) 22424980 ++ (42614562, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  rewrite S76rgt1.
  rewrite S76rgt2.
  (* step 5717: M pop12 (1,) *)
  apply (pop12 1 [4072330; 1399851; 843614; 101602; 12484; 5455; 3518; 428; 57; 5] 7532232 4753228 ((1, 1) :: repeat (1, 2) 22424980 ++ (42614562, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); exact S76rgt3.
Qed.

(* CASCADE76gu: steps 5718-5718 of the CASCADE76 chain. *)
