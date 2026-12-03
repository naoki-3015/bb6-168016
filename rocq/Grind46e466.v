Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 434). *)
Lemma NUM78X710 : 1287173525 = 1287173527 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
