Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 691). *)
Lemma NUM78X3842 : 279428301 = 2 * 6765214 + 265897873.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
