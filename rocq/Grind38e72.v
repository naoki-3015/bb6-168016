Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 74). *)
Lemma NUM70X380 : 83962875 = S 83962874.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
