Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 63). *)
Lemma NUM70X211 : 229182670 = 229182672 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
