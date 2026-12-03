Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 970). *)
Lemma NUM78X1424 : 66454009 = 66454011 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
