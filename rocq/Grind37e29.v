Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 124). *)
Lemma NUM69X575 : 93320204 = 93320206 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
