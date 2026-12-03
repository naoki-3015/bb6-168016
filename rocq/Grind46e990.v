Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 906). *)
Lemma NUM78X3476 : 87838668 = S 87838667.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
