Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 71). *)
Lemma NUM69X427 : 379530114 = S 379530113.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
