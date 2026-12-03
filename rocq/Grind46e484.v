Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 450). *)
Lemma NUM78X2391 : 1159424850 = 1159424852 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
