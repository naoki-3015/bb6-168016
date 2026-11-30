Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 17). *)
Lemma NUM73X1 : 145941053090 = S 145941053089.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
