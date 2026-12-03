Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 422). *)
Lemma NUM78X4482 : 1368014609 = 1368014611 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
