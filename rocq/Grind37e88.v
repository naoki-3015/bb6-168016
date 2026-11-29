Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 178). *)
Lemma NUM69X415 : 42210018 = S 42210017.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
