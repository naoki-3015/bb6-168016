Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1011). *)
Lemma NUM78X259 : 59688366 = 59688367 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
