Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 128). *)
Lemma NUM69X581 : 93320200 = 93320202 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
