Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 121). *)
Lemma NUM69X639 : 100573234 = 100573236 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
