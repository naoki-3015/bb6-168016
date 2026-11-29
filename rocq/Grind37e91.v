Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 180). *)
Lemma NUM69X433 : 42210017 = S 42210016.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
