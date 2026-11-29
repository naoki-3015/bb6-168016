Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 131). *)
Lemma NUM69X412 : 82212980 = 82212981 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
