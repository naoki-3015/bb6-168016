(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67ea. *)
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
               Grind35e4 Grind35e41 Grind35e42 Grind35e43 Grind35e44 Grind35e46 Grind35e5 Grind35e71 Grind35e72 Grind35e73 Grind35m11 Grind35m3 Grind35m4 Grind35g82.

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

Lemma CASCADE67ea : forall w,
  hsteps (HB [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 34706888 1 52511811 ((15581115, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 52511810 1 15581114 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 3716: sTUP *)
  apply (hsteps_trans _ (HC [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 34706888 52511810 2 ((15581113, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X481.
    rewrite NUM67X482.
    apply (sTUP [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 34706888 52511811 15581115 2 ((1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3717: hGRIND_even 26255903 *)
  apply (hsteps_trans _ (HB [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 34706887 1 52511810 ((2, 2) :: (15581113, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X483.
    rewrite NUM67X484.
    apply (hGRIND_even 26255903 [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 34706887 ((15581113, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u3717 | exact P67s3717].
  }
  (* step 3718: P TUP2_1 *)
  apply (hsteps_trans _ (HC [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 52511810 1 2 ((15581111, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X485.
    rewrite NUM67X486.
    rewrite NUM67X487.
    apply (sTUP2_1 [5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 34706887 52511809 15581113 ((1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3719: P TDN *)
  apply (hsteps_trans _ (HB [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 52511810 1 4 ((15581111, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 52511810 ((15581111, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 3720: sTUP *)
  apply (hsteps_trans _ (HC [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 52511810 3 2 ((15581109, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X488.
    apply (sTUP [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 52511810 4 15581111 2 ((1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3721: CLEANG_odd 7790553 *)
  rewrite NUM67X489.
  rewrite NUM67X490.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) by sec_eq.
  apply (CLEANG_odd 7790553 [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 52511810 ((1, 1) :: repeat (1, 2) 142091712 ++ (350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact P67s3721.
Qed.

(* CASCADE67eb: steps 3722-3722 of the CASCADE67 chain. *)
