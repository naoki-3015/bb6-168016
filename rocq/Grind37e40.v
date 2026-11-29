Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 134). *)
Lemma NUM69X29 : 76004240 = S 76004239.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
