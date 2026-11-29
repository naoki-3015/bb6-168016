Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 64). *)
Lemma NUM70X216 : 229182668 = 229182670 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
