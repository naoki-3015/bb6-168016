Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 454). *)
Lemma NUM78X1785 : 1158387562 = 1158387564 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
