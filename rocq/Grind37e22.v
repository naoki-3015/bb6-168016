Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 118). *)
Lemma NUM69X445 : 100894932 = S 100894931.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
