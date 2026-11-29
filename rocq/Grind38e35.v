Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 40). *)
Lemma NUM70X393 : 1181183951 = S 1181183950.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
