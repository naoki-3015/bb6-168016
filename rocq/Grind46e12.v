Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1008). *)
Lemma NUM78X4078 : 60678046 = 60678047 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
