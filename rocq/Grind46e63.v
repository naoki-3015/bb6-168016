Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1054). *)
Lemma NUM78X2533 : 51002301 = 2 * 6272977 + 38456347.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
