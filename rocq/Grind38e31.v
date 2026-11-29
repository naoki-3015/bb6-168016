Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 37). *)
Lemma NUM70X23 : 1234351400 = 1234351402 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM70X84 : 10703 = S 10702.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
