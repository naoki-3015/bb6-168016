Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 448). *)
Lemma NUM78X4178 : 1184348452 = S 1184348451.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
