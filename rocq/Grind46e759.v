Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 699). *)
Lemma NUM78X521 : 271052975 = S 271052974.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
