Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 969). *)
Lemma NUM78X1419 : 66454011 = 66454013 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
