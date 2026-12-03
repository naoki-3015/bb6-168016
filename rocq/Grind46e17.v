Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1012). *)
Lemma NUM78X261 : 59688366 = 2 * 29844181 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
