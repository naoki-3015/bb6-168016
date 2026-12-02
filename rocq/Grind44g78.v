(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76dr. *)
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
               Grind44g77.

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

Lemma CASCADE76dr : forall w,
  hsteps (HB [117747; 71273; 11273; 6322; 790; 211; 111; 35; 20; 0] 114297 1 3 (repeat (1, 2) 517012 ++ (126740804, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [117747; 71273; 11273; 6322; 790; 211; 111; 35; 20; 0] 631309 1 1034027 ((126740804, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 631309 with (114297 + 517012)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1034027 with (3 + 2 * 517012)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3144: M pop12 (517012,) *)
  apply (pop12 517012 [117747; 71273; 11273; 6322; 790; 211; 111; 35; 20; 0] 114297 3 ((126740804, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76ds: steps 3145-3200 of the CASCADE76 chain. *)
