Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 75). *)
Lemma NUM70X368 : 83962874 = 83962875 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
