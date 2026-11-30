Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 234). *)
Lemma NUM72X368 : 60271750 = S 60271749.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
