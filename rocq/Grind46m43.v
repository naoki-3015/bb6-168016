Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s16278 : 5351154472 + 1 <= 6574647719.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78u26451 : 1 <= 19816596.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
