Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 739). *)
Lemma NUM78X2291 : 228890628 = 228890630 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
