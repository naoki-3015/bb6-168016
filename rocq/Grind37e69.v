Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 160). *)
Lemma NUM69X750 : 51478800 = 2 * 25739399 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
