Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 736). *)
Lemma NUM78X2293 : 228890632 = 2 * 114445313 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
