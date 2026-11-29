Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 65). *)
Lemma NUM70X217 : 229182666 = 229182668 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
