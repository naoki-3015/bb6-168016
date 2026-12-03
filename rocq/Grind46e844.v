Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 775). *)
Lemma NUM78X1783 : 190527758 = S 190527757.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
