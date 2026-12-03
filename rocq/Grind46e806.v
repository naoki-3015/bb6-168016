Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 740). *)
Lemma NUM78X2292 : 228890628 = 2 * 114445313 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
