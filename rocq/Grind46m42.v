Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s16250 : 5351154472 <= 6574647719.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s19191 : 19137561 <= 19935304.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
