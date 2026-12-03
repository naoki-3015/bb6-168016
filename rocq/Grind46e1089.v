Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 996). *)
Lemma NUM78X1492 : 62938594 = 62938596 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
