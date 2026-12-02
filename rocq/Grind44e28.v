Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 123). *)
Lemma NUM76X839 : 2198967363 = 2 * 299289317 + 1600388729.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
