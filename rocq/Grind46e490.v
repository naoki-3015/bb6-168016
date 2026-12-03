Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 456). *)
Lemma NUM78X1787 : 1158387560 = 2 * 190527758 + 777332044.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
